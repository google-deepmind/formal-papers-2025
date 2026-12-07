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

public import Papers.arxiv_2501_03347.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuity Properties of Generalized Radii and Restricted Centers

This module formalizes Section 4 of Das and Paul (`arXiv:2501.03347`), establishing local
Lipschitz continuity of the generalized radius and restricted generalized radius, localization
bounds for restricted $f$-centers, metric-$\tau$ upper semicontinuity of the restricted
$f$-center map under $\tau$-$\mathscr{F}_{cwm}$-SACP, and a three-dimensional finite-dimensional
counterexample (following Deutsch and Kenderov, 1983) showing that lower semicontinuity and
set-valued continuity can fail even when $\mathscr{F}_{cmc}$-SACP holds. All results are proved
under standard Lean axioms.

## Main declarations

- `lipschitzOn_bounded_genRadius`: Proposition 4.1, local Lipschitz continuity of
  $x \mapsto r_f(x, F)$ on bounded subsets of $X$ for $f \in \mathscr{F}_{cm}(F)$.
- `restrictedRad_eq_sInf_inter_union_closedBall`,
  `restrictedRad_eq_sInf_norm_le`, `restrictedCent_subset_inter_union_closedBall`,
  `restrictedCent_subset_inter_iInter_closedBall`: Proposition 4.2, variational
  truncation of $\mathrm{rad}_Y^f(F)$ and closed-ball localization of $\mathrm{Cent}_Y^f(F)$.
- `FinCardSets`, `tupleDistProfile`, `tupleGenRadius`, `tupleRestrictedRad`,
  `tupleRestrictedCent`: $N$-tuple distance profiles, generalized radii, and restricted centers
  on `Fin N → X` (equipped with the $\ell_\infty$ product metric) and $\mathcal{F}_N(X)$.
- `lipschitzOn_bounded_tupleRestrictedRad`: Proposition 4.3, local Lipschitz continuity of
  $F \mapsto \mathrm{rad}_Y^f(F)$ on bounded subsets of $N$-tuples for $f \in \mathscr{F}_{cm}$.
- `IsOpenTau`, `IsSetValuedUpperSemicontinuous`,
  `isSetValuedUpperSemicontinuous_tupleRestrictedCent`: Definition 4.4 and Theorem 4.5,
  metric-$\tau$ upper semicontinuity of $\mathrm{Cent}_Y^f$ when $(X, Y, \mathcal{F}(X))$ has
  $\tau$-$\mathscr{F}_{cwm}$-SACP.
- `DKSpace`, `dkLineSubmodule`, `hasTauFSACP_norm_of_finiteDimensional`,
  `not_lowerSemicontinuous_dkRestrictedChebyshevCent`,
  `not_continuous_dkRestrictedChebyshevCent`: Remark 4.6, a one-dimensional subspace $Y$ of a
  three-dimensional Banach space $X$ such that $(X, Y, \mathcal{F}(X))$ has
  norm-$\mathscr{F}_{cmc}$-SACP while $x \mapsto \mathrm{Cent}_Y(\{x\})$ is not lower
  semicontinuous and not continuous.
-/

public section

open Bornology Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2501_03347

section Section4LipschitzAndLocalization

private lemma apply_le_weightedFn {α : Type*} {F : Set α}
    (ρ φ : BoundedNonnegFn F) (t : F) :
    ρ t * φ t ≤ weightedFn ρ φ := by
  refine le_csSup ?_ (mem_range_self t)
  obtain ⟨M, hM⟩ := φ.bddAbove
  obtain ⟨K, hK⟩ := ρ.bddAbove
  refine ⟨max K 0 * max M 0, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact mul_le_mul ((hK (mem_range_self s)).trans (le_max_left K 0))
    ((hM (mem_range_self s)).trans (le_max_left M 0)) (φ.nonneg s) (le_max_right K 0)

private lemma chebyshevRadius_eq_sSup {E : Type*} [NormedAddCommGroup E]
    (x : E) {F : Set E} (hF : IsBounded F) :
    chebyshevRadius x hF = sSup (range fun t : F ↦ ‖x - (t : E)‖) := by
  have h : (fun t : F ↦ (BoundedNonnegFn.const 1 zero_le_one) t * distProfile x hF t) =
      (fun t : F ↦ ‖x - (t : E)‖) := by
    ext t
    simp [BoundedNonnegFn.const_apply, distProfile_apply]
  exact congr_arg sSup (congr_arg range h)

private lemma restrictedChebyshevRad_eq_sInf {E : Type*} [NormedAddCommGroup E]
    (V : Set E) {F : Set E} (hF : IsBounded F) :
    restrictedChebyshevRad V hF = sInf ((fun x : E ↦ chebyshevRadius x hF) '' V) := rfl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
/-- Helper bound: for a nonempty bounded set `F` and `0 < ε`, there exists `y₀ ∈ V` whose distances
to all points of `F` are bounded by `restrictedChebyshevRad V hF + ε`. -/
private lemma exists_mem_forall_dist_le_restrictedChebyshevRad_add
    {V : Set X} (hV : V.Nonempty) {F : Set X} (hF : IsBounded F) {ε : ℝ} (hε : 0 < ε) :
    ∃ y₀ ∈ V, ∀ t : F, ‖y₀ - (t : X)‖ ≤ restrictedChebyshevRad V hF + ε := by
  have hex :
      (approxRestrictedCent ε V (weightedFn (BoundedNonnegFn.const 1 zero_le_one)) hF).Nonempty :=
    approxRestrictedCent_nonempty hV
      (fun _ ↦ Real.sSup_nonneg
        (by rintro _ ⟨t, rfl⟩; exact mul_nonneg zero_le_one (BoundedNonnegFn.nonneg _ t)))
      hF hε
  obtain ⟨y₀, hy₀V, hy₀_le⟩ := hex
  refine ⟨y₀, hy₀V, fun t ↦ ?_⟩
  have h1 := apply_le_weightedFn (BoundedNonnegFn.const 1 zero_le_one) (distProfile y₀ hF) t
  have hy₀_cheb :
      weightedFn (BoundedNonnegFn.const 1 zero_le_one) (distProfile y₀ hF) ≤
        restrictedChebyshevRad V hF + ε := hy₀_le
  simpa only [BoundedNonnegFn.const_apply, one_mul, distProfile_apply] using h1.trans hy₀_cheb

omit [NormedSpace ℝ X] in
/-- **Proposition 4.1**: for $F \in \mathcal{F}(X)$ (more generally any nonempty
bounded $F \subseteq X$) and $f \in \mathscr{F}_{cm}(F)$, the map $x \mapsto r_f(x, F)$ is
Lipschitz continuous on every bounded subset $B \subseteq X$. -/
theorem lipschitzOn_bounded_genRadius {F : Set X} (hne : F.Nonempty) (hF : IsBounded F)
    {f : BoundedNonnegFn F → ℝ} (hf : f ∈ familyCm F) {B : Set X} (hB : IsBounded B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ B, ∀ y ∈ B,
      |genRadius f x hF - genRadius f y hF| ≤ L * ‖x - y‖ := by
  obtain ⟨C_F, hC_F⟩ := isBounded_iff_forall_norm_le.mp hF
  obtain ⟨C_B, hC_B⟩ := isBounded_iff_forall_norm_le.mp hB
  let R : ℝ := max C_B 0 + max C_F 0
  have hR : 0 ≤ R := by positivity
  obtain ⟨L, hL0, hLip⟩ := lipschitzOn_bounded_of_mem_familyCm hne hf hR
  refine ⟨L, hL0, fun x hx y hy ↦ ?_⟩
  have hpx : (distProfile x hF).supNorm ≤ R := by
    refine (distProfile_supNorm_le x hne hF fun t ht ↦ hC_F t ht).trans ?_
    exact add_le_add ((hC_B x hx).trans (le_max_left C_B 0)) (le_max_left C_F 0)
  have hpy : (distProfile y hF).supNorm ≤ R := by
    refine (distProfile_supNorm_le y hne hF fun t ht ↦ hC_F t ht).trans ?_
    exact add_le_add ((hC_B y hy).trans (le_max_left C_B 0)) (le_max_left C_F 0)
  have hdist : BoundedNonnegFn.supDist (distProfile x hF) (distProfile y hF) ≤ ‖x - y‖ := by
    rw [BoundedNonnegFn.supDist_le_iff hne]
    intro t
    calc
      |‖x - (t : X)‖ - ‖y - (t : X)‖| ≤ ‖(x - (t : X)) - (y - (t : X))‖ :=
        abs_norm_sub_norm_le _ _
      _ = ‖x - y‖ := by rw [sub_sub_sub_cancel_right]
  calc
    |genRadius f x hF - genRadius f y hF| ≤
        L * BoundedNonnegFn.supDist (distProfile x hF) (distProfile y hF) := hLip hpx hpy
    _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_left hdist hL0

/-- **Proposition 4.2(a), first equality**: for a subspace $Y \subseteq X$, a
nonempty bounded set $F \subseteq X$, a nonnegative monotone function $f$, and $\varepsilon > 0$,
$\mathrm{rad}_Y^f(F)$ is attained by taking the infimum over
$Y \cap \bigcup_{t \in F} B[t, \mathrm{rad}_Y(F) + \varepsilon]$. -/
theorem restrictedRad_eq_sInf_inter_union_closedBall (Y : Submodule ℝ X)
    {F : Set X} (hne : F.Nonempty) (hF : IsBounded F)
    {f : BoundedNonnegFn F → ℝ} (hf0 : ∀ φ, 0 ≤ f φ) (hmon : IsMonotoneFn f)
    {ε : ℝ} (hε : 0 < ε) :
    restrictedRad (Y : Set X) f hF =
      sInf ((fun y : X ↦ genRadius f y hF) ''
        ((Y : Set X) ∩ ⋃ t : F, Metric.closedBall (t : X)
          (restrictedChebyshevRad (Y : Set X) hF + ε))) := by
  set S₁ : Set X := (Y : Set X) ∩ ⋃ t : F, Metric.closedBall (t : X)
    (restrictedChebyshevRad (Y : Set X) hF + ε)
  have hY_ne : (Y : Set X).Nonempty := ⟨0, Y.zero_mem⟩
  obtain ⟨y₀, hy₀Y, hy₀_le⟩ := exists_mem_forall_dist_le_restrictedChebyshevRad_add hY_ne hF hε
  have ⟨t₀, ht₀⟩ := hne
  have hy₀_mem : y₀ ∈ S₁ := by
    refine ⟨hy₀Y, mem_iUnion.mpr ⟨⟨t₀, ht₀⟩, ?_⟩⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy₀_le ⟨t₀, ht₀⟩
  have hS₁_ne : S₁.Nonempty := ⟨y₀, hy₀_mem⟩
  have hbddY : BddBelow ((fun y : X ↦ genRadius f y hF) '' (Y : Set X)) :=
    bddBelow_genRadius_image (Y : Set X) hf0 hF
  refine le_antisymm ?_ ?_
  · exact csInf_le_csInf hbddY (hS₁_ne.image _) (image_mono inter_subset_left)
  · refine le_csInf (hY_ne.image _) ?_
    rintro _ ⟨y, hyY, rfl⟩
    by_cases hyS₁ : y ∈ S₁
    · exact csInf_le (bddBelow_genRadius_image S₁ hf0 hF) (mem_image_of_mem _ hyS₁)
    · have hy_far : ∀ t : F, restrictedChebyshevRad (Y : Set X) hF + ε < ‖y - (t : X)‖ := by
        intro t
        by_contra! hle
        apply hyS₁
        refine ⟨hyY, mem_iUnion.mpr ⟨t, ?_⟩⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hle
      have hdom : distProfile y₀ hF ≤ distProfile y hF := fun t ↦
        (hy₀_le t).trans (hy_far t).le
      exact (csInf_le (bddBelow_genRadius_image S₁ hf0 hF) (mem_image_of_mem _ hy₀_mem)).trans
        (hmon hdom)

/-- **Proposition 4.2(a), second equality**: $\mathrm{rad}_Y^f(F)$ is also equal to
the infimum over $y \in Y$ satisfying
$\|y\| \le \sup_{t \in F} \|t\| + \mathrm{rad}_Y(F) + \varepsilon$. -/
theorem restrictedRad_eq_sInf_norm_le (Y : Submodule ℝ X)
    {F : Set X} (hne : F.Nonempty) (hF : IsBounded F)
    {f : BoundedNonnegFn F → ℝ} (hf0 : ∀ φ, 0 ≤ f φ) (hmon : IsMonotoneFn f)
    {ε : ℝ} (hε : 0 < ε) :
    restrictedRad (Y : Set X) f hF =
      sInf ((fun y : X ↦ genRadius f y hF) ''
        {y ∈ (Y : Set X) | ‖y‖ ≤
          sSup (range fun t : F ↦ ‖(t : X)‖) + restrictedChebyshevRad (Y : Set X) hF + ε}) := by
  set S₁ : Set X := (Y : Set X) ∩ ⋃ t : F, Metric.closedBall (t : X)
    (restrictedChebyshevRad (Y : Set X) hF + ε)
  set S₂ : Set X := {y ∈ (Y : Set X) | ‖y‖ ≤
    sSup (range fun t : F ↦ ‖(t : X)‖) + restrictedChebyshevRad (Y : Set X) hF + ε}
  have hY_ne : (Y : Set X).Nonempty := ⟨0, Y.zero_mem⟩
  obtain ⟨y₀, hy₀Y, hy₀_le⟩ := exists_mem_forall_dist_le_restrictedChebyshevRad_add hY_ne hF hε
  have ⟨t₀, ht₀⟩ := hne
  have hy₀_mem : y₀ ∈ S₁ := by
    refine ⟨hy₀Y, mem_iUnion.mpr ⟨⟨t₀, ht₀⟩, ?_⟩⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy₀_le ⟨t₀, ht₀⟩
  have hsub₁₂ : S₁ ⊆ S₂ := by
    rintro y ⟨hyY, hyU⟩
    obtain ⟨t, ht_ball⟩ := mem_iUnion.mp hyU
    rw [Metric.mem_closedBall, dist_eq_norm] at ht_ball
    have hbdd_norms : BddAbove (range fun s : F ↦ ‖(s : X)‖) := by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hF
      exact ⟨C, by rintro _ ⟨s, rfl⟩; exact hC s s.2⟩
    have ht_le : ‖(t : X)‖ ≤ sSup (range fun s : F ↦ ‖(s : X)‖) :=
      le_csSup hbdd_norms (mem_range_self t)
    refine ⟨hyY, ?_⟩
    calc
      ‖y‖ = ‖(y - (t : X)) + (t : X)‖ := by abel_nf
      _ ≤ ‖y - (t : X)‖ + ‖(t : X)‖ := norm_add_le _ _
      _ ≤ (restrictedChebyshevRad (Y : Set X) hF + ε) + sSup (range fun s : F ↦ ‖(s : X)‖) :=
        add_le_add ht_ball ht_le
      _ = sSup (range fun s : F ↦ ‖(s : X)‖) + restrictedChebyshevRad (Y : Set X) hF + ε := by ring
  have hS₁_ne : S₁.Nonempty := ⟨y₀, hy₀_mem⟩
  have hS₂_ne : S₂.Nonempty := hS₁_ne.mono hsub₁₂
  have hbddY : BddBelow ((fun y : X ↦ genRadius f y hF) '' (Y : Set X)) :=
    bddBelow_genRadius_image (Y : Set X) hf0 hF
  have hbdd₂ : BddBelow ((fun y : X ↦ genRadius f y hF) '' S₂) :=
    bddBelow_genRadius_image S₂ hf0 hF
  have h1 : restrictedRad (Y : Set X) f hF ≤ sInf ((fun y : X ↦ genRadius f y hF) '' S₂) :=
    csInf_le_csInf hbddY (hS₂_ne.image _) (image_mono fun _ hy ↦ hy.1)
  have h2 : sInf ((fun y : X ↦ genRadius f y hF) '' S₂) ≤
      sInf ((fun y : X ↦ genRadius f y hF) '' S₁) :=
    csInf_le_csInf hbdd₂ (hS₁_ne.image _) (image_mono hsub₁₂)
  have hrad_eq := restrictedRad_eq_sInf_inter_union_closedBall Y hne hF hf0 hmon hε
  rw [hrad_eq] at h1 ⊢
  exact (le_antisymm h2 h1).symm

/-- **Proposition 4.2(b)**: if $f$ is weakly strictly monotone, then every
restricted $f$-center in $Y$ lies within $\mathrm{rad}_Y(F) + \varepsilon$ of at least one point
of $F$. -/
theorem restrictedCent_subset_inter_union_closedBall (Y : Submodule ℝ X)
    {F : Set X} (hF : IsBounded F)
    {f : BoundedNonnegFn F → ℝ} (hf0 : ∀ φ, 0 ≤ f φ) (hwsm : IsWeaklyStrictlyMonotoneFn f)
    {ε : ℝ} (hε : 0 < ε) :
    restrictedCent (Y : Set X) f hF ⊆
      (Y : Set X) ∩ ⋃ t : F, Metric.closedBall (t : X)
        (restrictedChebyshevRad (Y : Set X) hF + ε) := by
  rintro y ⟨hyY, hyeq⟩
  refine ⟨hyY, ?_⟩
  by_contra hyU
  have hy_far : ∀ t : F, restrictedChebyshevRad (Y : Set X) hF + ε < ‖y - (t : X)‖ := by
    intro t
    by_contra! hle
    apply hyU
    refine mem_iUnion.mpr ⟨t, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hle
  obtain ⟨y₀, hy₀Y, hy₀_le⟩ :=
    exists_mem_forall_dist_le_restrictedChebyshevRad_add ⟨0, Y.zero_mem⟩ hF hε
  have hstrict : ∀ t : F, distProfile y₀ hF t < distProfile y hF t := fun t ↦
    (hy₀_le t).trans_lt (hy_far t)
  have hlt : genRadius f y₀ hF < genRadius f y hF := hwsm.2 hstrict
  have hle : restrictedRad (Y : Set X) f hF ≤ genRadius f y₀ hF :=
    restrictedRad_le_genRadius hf0 hF hy₀Y
  linarith

/-- **Proposition 4.2(c)**: if $f$ is weakly strictly monotone, then every
restricted $f$-center in $Y$ lies within $\mathrm{rad}_Y(F) + \mathrm{diam}(F) + \varepsilon$ of
every point of $F$. -/
theorem restrictedCent_subset_inter_iInter_closedBall (Y : Submodule ℝ X)
    {F : Set X} (hF : IsBounded F)
    {f : BoundedNonnegFn F → ℝ} (hf0 : ∀ φ, 0 ≤ f φ) (hwsm : IsWeaklyStrictlyMonotoneFn f)
    {ε : ℝ} (hε : 0 < ε) :
    restrictedCent (Y : Set X) f hF ⊆
      (Y : Set X) ∩ ⋂ t : F, Metric.closedBall (t : X)
        (restrictedChebyshevRad (Y : Set X) hF + Metric.diam F + ε) := by
  intro y hy
  obtain ⟨hyY, hyU⟩ := restrictedCent_subset_inter_union_closedBall Y hF hf0 hwsm hε hy
  obtain ⟨t₀, ht₀_ball⟩ := mem_iUnion.mp hyU
  rw [Metric.mem_closedBall] at ht₀_ball
  refine ⟨hyY, mem_iInter.mpr fun t ↦ ?_⟩
  rw [Metric.mem_closedBall]
  calc
    dist y (t : X) ≤ dist y (t₀ : X) + dist (t₀ : X) (t : X) := dist_triangle _ _ _
    _ ≤ (restrictedChebyshevRad (Y : Set X) hF + ε) + Metric.diam F :=
      add_le_add ht₀_ball (Metric.dist_le_diam_of_mem hF t₀.2 t.2)
    _ = restrictedChebyshevRad (Y : Set X) hF + Metric.diam F + ε := by ring

end Section4LipschitzAndLocalization

/-! ### Metric on $N$-tuples, $\mathcal{F}_N(X)$, and Proposition 4.3 -/

section TupleMetricsAndProposition43

/-- $\mathcal{F}_N(X)$: the collection of all finite subsets of `X` having cardinality `N`. -/
@[expose] def FinCardSets (N : ℕ) (X : Type*) : Set (Set X) :=
  {F : Set X | F.Finite ∧ F.ncard = N}

/-- Pullback of a profile on `range x` along `i ↦ x i`. -/
@[expose] def pullbackRangeProfile {X : Type*} {N : ℕ} (x : Fin N → X)
    (ψ : BoundedNonnegFn (range x)) :
    BoundedNonnegFn (univ : Set (Fin N)) where
  toFun i := ψ ⟨x i.1, mem_range_self i.1⟩
  nonneg' i := ψ.nonneg ⟨x i.1, mem_range_self i.1⟩
  bddAbove' := (Set.toFinite _).bddAbove

/-- Induced functional on `BoundedNonnegFn (range x)` from `f : BoundedNonnegFn univ → ℝ`. -/
@[expose] def inducedRangeFn {X : Type*} {N : ℕ} (x : Fin N → X)
    (f : BoundedNonnegFn (univ : Set (Fin N)) → ℝ) (ψ : BoundedNonnegFn (range x)) : ℝ :=
  f (pullbackRangeProfile x ψ)

theorem inducedRangeFn_mem_familyCwm {X : Type*} {N : ℕ} (x : Fin N → X)
    {f : BoundedNonnegFn (univ : Set (Fin N)) → ℝ} (hf : f ∈ familyCwm (univ : Set (Fin N))) :
    inducedRangeFn x f ∈ familyCwm (range x) := by
  refine ⟨fun ψ ↦ hf.1 _, fun ψ₁ ψ₂ a b ha hb hab ↦ ?_,
    ⟨fun ψ₁ ψ₂ hle ↦ hf.2.2.1 fun i ↦ hle ⟨x i.1, mem_range_self i.1⟩,
     fun ψ₁ ψ₂ hlt ↦ hf.2.2.2 fun i ↦ hlt ⟨x i.1, mem_range_self i.1⟩⟩⟩
  have hlin : pullbackRangeProfile x (BoundedNonnegFn.linComb a ha ψ₁ b hb ψ₂) =
      BoundedNonnegFn.linComb a ha (pullbackRangeProfile x ψ₁) b hb
        (pullbackRangeProfile x ψ₂) := by
    ext i
    rfl
  rw [inducedRangeFn, hlin]
  exact hf.2.1 ha hb hab

/-- For an injective `N`-tuple `x : Fin N → X`, `range x` belongs to `FinCardSets N X`. -/
theorem range_mem_finCardSets_of_injective {X : Type*} {N : ℕ} {x : Fin N → X}
    (hx : Function.Injective x) :
    range x ∈ FinCardSets N X := by
  refine ⟨finite_range x, ?_⟩
  rw [Set.ncard_range_of_injective hx, Nat.card_eq_fintype_card,
    Fintype.card_fin]

variable {X : Type*} [NormedAddCommGroup X]

/-- The $N$-tuple distance profile $i \mapsto \|y - x_i\|$ in $\ell_\infty^+(\{0, \dots, N-1\})$. -/
@[expose] def tupleDistProfile {N : ℕ} (y : X) (x : Fin N → X) :
    BoundedNonnegFn (univ : Set (Fin N)) where
  toFun i := ‖y - x i.1‖
  nonneg' _ := norm_nonneg _
  bddAbove' := (Set.toFinite _).bddAbove

@[simp]
theorem tupleDistProfile_apply {N : ℕ} (y : X) (x : Fin N → X) (i : (univ : Set (Fin N))) :
    tupleDistProfile y x i = ‖y - x i.1‖ := rfl

/-- The generalized $f$-radius $r_f(y, (x_1, \dots, x_N)) = f((\|y - x_i\|)_{i=1}^N)$. -/
@[expose] def tupleGenRadius {N : ℕ} (f : BoundedNonnegFn (univ : Set (Fin N)) → ℝ)
    (y : X) (x : Fin N → X) : ℝ :=
  f (tupleDistProfile y x)

/-- The restricted generalized $f$-radius $\mathrm{rad}_V^f(x_1, \dots, x_N)$. -/
@[expose] noncomputable def tupleRestrictedRad {N : ℕ} (V : Set X)
    (f : BoundedNonnegFn (univ : Set (Fin N)) → ℝ) (x : Fin N → X) : ℝ :=
  sInf ((fun y : X ↦ tupleGenRadius f y x) '' V)

/-- The restricted $f$-center set $\mathrm{Cent}_V^f(x_1, \dots, x_N)$. -/
@[expose] noncomputable def tupleRestrictedCent {N : ℕ} (V : Set X)
    (f : BoundedNonnegFn (univ : Set (Fin N)) → ℝ) (x : Fin N → X) : Set X :=
  {y ∈ V | tupleGenRadius f y x = tupleRestrictedRad V f x}

@[simp]
theorem mem_tupleRestrictedCent_iff {N : ℕ} {V : Set X}
    {f : BoundedNonnegFn (univ : Set (Fin N)) → ℝ} {x : Fin N → X} {y : X} :
    y ∈ tupleRestrictedCent V f x ↔ y ∈ V ∧ tupleGenRadius f y x = tupleRestrictedRad V f x :=
  Iff.rfl

theorem genRadius_inducedRangeFn {N : ℕ} (x : Fin N → X)
    (f : BoundedNonnegFn (univ : Set (Fin N)) → ℝ) (y : X) :
    genRadius (inducedRangeFn x f) y (finite_range x).isBounded = tupleGenRadius f y x := by
  rw [genRadius_def]
  simp only [inducedRangeFn, tupleGenRadius]
  refine congrArg f ?_
  ext i
  rfl

theorem restrictedRad_inducedRangeFn {N : ℕ} (V : Set X) (x : Fin N → X)
    (f : BoundedNonnegFn (univ : Set (Fin N)) → ℝ) :
    restrictedRad V (inducedRangeFn x f) (finite_range x).isBounded = tupleRestrictedRad V f x := by
  rw [restrictedRad_def, tupleRestrictedRad]
  exact congrArg (fun g : X → ℝ ↦ sInf (g '' V)) (funext fun y ↦ genRadius_inducedRangeFn x f y)

theorem restrictedCent_inducedRangeFn {N : ℕ} (V : Set X) (x : Fin N → X)
    (f : BoundedNonnegFn (univ : Set (Fin N)) → ℝ) :
    restrictedCent V (inducedRangeFn x f) (finite_range x).isBounded =
      tupleRestrictedCent V f x := by
  ext y
  simp only [mem_restrictedCent_iff, mem_tupleRestrictedCent_iff]
  rw [genRadius_inducedRangeFn x f y, restrictedRad_inducedRangeFn V x f]

variable [NormedSpace ℝ X]

/-- Truncation lemma for `tupleRestrictedRad` on a linear subspace `Y : Submodule ℝ X`. -/
private lemma tupleRestrictedRad_eq_sInf_norm_le {N : ℕ} (hN : 0 < N) (Y : Submodule ℝ X)
    {f : BoundedNonnegFn (univ : Set (Fin N)) → ℝ}
    (hf0 : ∀ φ, 0 ≤ f φ) (hmon : IsMonotoneFn f) (x : Fin N → X) {ε : ℝ} (hε : 0 < ε) :
    tupleRestrictedRad (Y : Set X) f x =
      sInf ((fun y : X ↦ tupleGenRadius f y x) '' {y ∈ (Y : Set X) | ‖y‖ ≤ 2 * ‖x‖ + ε}) := by
  let i₀ : Fin N := ⟨0, hN⟩
  have hY_ne : (Y : Set X).Nonempty := ⟨0, Y.zero_mem⟩
  set F : Set X := range x
  have hF : IsBounded F := (finite_range x).isBounded
  let t₀ : F := ⟨x i₀, mem_range_self i₀⟩
  obtain ⟨y₀, hy₀Y, hy₀_le⟩ := exists_mem_forall_dist_le_restrictedChebyshevRad_add hY_ne hF hε
  have hcheb0 : chebyshevRadius (0 : X) hF ≤ ‖x‖ := by
    rw [chebyshevRadius_eq_sSup]
    refine csSup_le ⟨‖(0 : X) - (t₀ : X)‖, mem_range_self t₀⟩ ?_
    rintro _ ⟨⟨_, i, rfl⟩, rfl⟩
    simp only [zero_sub, norm_neg]
    exact norm_le_pi_norm x i
  have hrad_le : restrictedChebyshevRad (Y : Set X) hF ≤ ‖x‖ := by
    refine (restrictedRad_le_genRadius (fun φ ↦ ?_) hF Y.zero_mem).trans hcheb0
    have h1 : φ t₀ ≤ weightedFn (BoundedNonnegFn.const 1 zero_le_one) φ := by
      simpa only [BoundedNonnegFn.const_apply, one_mul] using
        apply_le_weightedFn (BoundedNonnegFn.const 1 zero_le_one) φ t₀
    exact (φ.nonneg t₀).trans h1
  have hy₀_dist (i : Fin N) : ‖y₀ - x i‖ ≤ ‖x‖ + ε := by
    have h1 := hy₀_le ⟨x i, mem_range_self i⟩
    linarith
  set S : Set X := {y ∈ (Y : Set X) | ‖y‖ ≤ 2 * ‖x‖ + ε}
  have hy₀S : y₀ ∈ S := by
    refine ⟨hy₀Y, ?_⟩
    calc
      ‖y₀‖ = ‖(y₀ - x i₀) + x i₀‖ := by abel_nf
      _ ≤ ‖y₀ - x i₀‖ + ‖x i₀‖ := norm_add_le _ _
      _ ≤ (‖x‖ + ε) + ‖x‖ := add_le_add (hy₀_dist i₀) (norm_le_pi_norm x i₀)
      _ = 2 * ‖x‖ + ε := by ring
  have hbddY : BddBelow ((fun y : X ↦ tupleGenRadius f y x) '' (Y : Set X)) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact hf0 _⟩
  have hbddS : BddBelow ((fun y : X ↦ tupleGenRadius f y x) '' S) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact hf0 _⟩
  refine le_antisymm
    (csInf_le_csInf hbddY ⟨tupleGenRadius f y₀ x, mem_image_of_mem _ hy₀S⟩
      (image_mono fun _ h ↦ h.1)) ?_
  refine le_csInf (hY_ne.image _) ?_
  rintro _ ⟨y, hyY, rfl⟩
  by_cases hyS : y ∈ S
  · exact csInf_le hbddS (mem_image_of_mem _ hyS)
  · have hy_norm : 2 * ‖x‖ + ε < ‖y‖ := by
      by_contra! hle
      exact hyS ⟨hyY, hle⟩
    have hdom : tupleDistProfile y₀ x ≤ tupleDistProfile y x := by
      intro i
      have htri : ‖y‖ ≤ ‖y - x i.1‖ + ‖x i.1‖ := by
        simpa using norm_add_le (y - x i.1) (x i.1)
      have hxi : ‖x i.1‖ ≤ ‖x‖ := norm_le_pi_norm x i.1
      have hy0i := hy₀_dist i.1
      change ‖y₀ - x i.1‖ ≤ ‖y - x i.1‖
      linarith
    exact (csInf_le hbddS (mem_image_of_mem _ hy₀S)).trans (hmon hdom)

/-- Bound on the norm of any restricted $f$-center in `Y` when `f` is weakly strictly monotone. -/
private lemma norm_le_of_mem_tupleRestrictedCent {N : ℕ} (hN : 0 < N) (Y : Submodule ℝ X)
    {f : BoundedNonnegFn (univ : Set (Fin N)) → ℝ}
    (hf0 : ∀ φ, 0 ≤ f φ) (hwsm : IsWeaklyStrictlyMonotoneFn f) (x : Fin N → X)
    {y : X} (hy : y ∈ tupleRestrictedCent (Y : Set X) f x) :
    ‖y‖ ≤ 2 * ‖x‖ + 1 := by
  let i₀ : Fin N := ⟨0, hN⟩
  have hY_ne : (Y : Set X).Nonempty := ⟨0, Y.zero_mem⟩
  set F : Set X := range x
  have hF : IsBounded F := (finite_range x).isBounded
  let t₀ : F := ⟨x i₀, mem_range_self i₀⟩
  obtain ⟨y₀, hy₀Y, hy₀_le⟩ :=
    exists_mem_forall_dist_le_restrictedChebyshevRad_add hY_ne hF zero_lt_one
  have hcheb0 : chebyshevRadius (0 : X) hF ≤ ‖x‖ := by
    rw [chebyshevRadius_eq_sSup]
    refine csSup_le ⟨‖(0 : X) - (t₀ : X)‖, mem_range_self t₀⟩ ?_
    rintro _ ⟨⟨_, i, rfl⟩, rfl⟩
    simp only [zero_sub, norm_neg]
    exact norm_le_pi_norm x i
  have hrad_le : restrictedChebyshevRad (Y : Set X) hF ≤ ‖x‖ := by
    refine (restrictedRad_le_genRadius (fun φ ↦ ?_) hF Y.zero_mem).trans hcheb0
    have h1 : φ t₀ ≤ weightedFn (BoundedNonnegFn.const 1 zero_le_one) φ := by
      simpa only [BoundedNonnegFn.const_apply, one_mul] using
        apply_le_weightedFn (BoundedNonnegFn.const 1 zero_le_one) φ t₀
    exact (φ.nonneg t₀).trans h1
  by_contra! hy_gt
  have hstrict : ∀ i : (univ : Set (Fin N)), tupleDistProfile y₀ x i < tupleDistProfile y x i := by
    intro i
    have htri : ‖y‖ ≤ ‖y - x i.1‖ + ‖x i.1‖ := by
      simpa using norm_add_le (y - x i.1) (x i.1)
    have hxi : ‖x i.1‖ ≤ ‖x‖ := norm_le_pi_norm x i.1
    have hy0i : ‖y₀ - x i.1‖ ≤ ‖x‖ + 1 := by
      have h1 := hy₀_le ⟨x i.1, mem_range_self i.1⟩
      linarith
    change ‖y₀ - x i.1‖ < ‖y - x i.1‖
    linarith
  have hlt : tupleGenRadius f y₀ x < tupleGenRadius f y x := hwsm.2 hstrict
  have hle : tupleRestrictedRad (Y : Set X) f x ≤ tupleGenRadius f y₀ x :=
    csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact hf0 _⟩ (mem_image_of_mem _ hy₀Y)
  linarith [hy.2]

/-- **Proposition 4.3**: for a subspace $Y \subseteq X$, $N > 0$, and $f \in \mathscr{F}_{cm}$, the
restricted generalized radius $x \mapsto \mathrm{rad}_Y^f(x)$ is Lipschitz continuous on every
bounded subset $B \subseteq X^N$ (equipped with the $\ell_\infty$ product metric). -/
theorem lipschitzOn_bounded_tupleRestrictedRad {N : ℕ} (hN : 0 < N) (Y : Submodule ℝ X)
    {f : BoundedNonnegFn (univ : Set (Fin N)) → ℝ}
    (hf : f ∈ familyCm (univ : Set (Fin N))) {B : Set (Fin N → X)} (hB : IsBounded B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ B, ∀ x' ∈ B,
      |tupleRestrictedRad (Y : Set X) f x - tupleRestrictedRad (Y : Set X) f x'| ≤
        L * dist x x' := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB
  let M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right C 0
  let R : ℝ := 3 * M + 1
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨L, hL0, hLip⟩ := lipschitzOn_bounded_of_mem_familyCm univ_nonempty hf hR0
  refine ⟨L, hL0, fun x hx x' hx' ↦ ?_⟩
  have hxM : ‖x‖ ≤ M := (hC x hx).trans (le_max_left C 0)
  have hx'M : ‖x'‖ ≤ M := (hC x' hx').trans (le_max_left C 0)
  have one_sided (z z' : Fin N → X) (hzM : ‖z‖ ≤ M) (hz'M : ‖z'‖ ≤ M) :
      tupleRestrictedRad (Y : Set X) f z ≤ tupleRestrictedRad (Y : Set X) f z' + L * dist z z' := by
    let ε : ℝ := 1 + 2 * (M - ‖z'‖)
    have hε : 0 < ε := by dsimp [ε]; linarith
    rw [tupleRestrictedRad_eq_sInf_norm_le hN Y hf.1 hf.2.2 z' hε]
    have hball_eq : 2 * ‖z'‖ + ε = 2 * M + 1 := by dsimp [ε]; ring
    rw [hball_eq]
    set S : Set X := {y ∈ (Y : Set X) | ‖y‖ ≤ 2 * M + 1}
    have h0S : (0 : X) ∈ S := ⟨Y.zero_mem, by rw [norm_zero]; positivity⟩
    rw [← sub_le_iff_le_add]
    refine le_csInf ⟨tupleGenRadius f 0 z', mem_image_of_mem _ h0S⟩ ?_
    rintro _ ⟨y, ⟨hyY, hy_norm⟩, rfl⟩
    rw [sub_le_iff_le_add]
    have hpz : (tupleDistProfile y z).supNorm ≤ R := by
      rw [BoundedNonnegFn.supNorm_le_iff univ_nonempty]
      intro i
      change ‖y - z i.1‖ ≤ R
      calc
        ‖y - z i.1‖ ≤ ‖y‖ + ‖z i.1‖ := norm_sub_le _ _
        _ ≤ (2 * M + 1) + M := add_le_add hy_norm ((norm_le_pi_norm z i.1).trans hzM)
        _ = R := by dsimp [R]; ring
    have hpz' : (tupleDistProfile y z').supNorm ≤ R := by
      rw [BoundedNonnegFn.supNorm_le_iff univ_nonempty]
      intro i
      change ‖y - z' i.1‖ ≤ R
      calc
        ‖y - z' i.1‖ ≤ ‖y‖ + ‖z' i.1‖ := norm_sub_le _ _
        _ ≤ (2 * M + 1) + M := add_le_add hy_norm ((norm_le_pi_norm z' i.1).trans hz'M)
        _ = R := by dsimp [R]; ring
    have hsupd : BoundedNonnegFn.supDist (tupleDistProfile y z) (tupleDistProfile y z') ≤
        dist z z' := by
      rw [BoundedNonnegFn.supDist_le_iff univ_nonempty]
      intro i
      change |‖y - z i.1‖ - ‖y - z' i.1‖| ≤ dist z z'
      calc
        |‖y - z i.1‖ - ‖y - z' i.1‖| ≤ ‖(y - z i.1) - (y - z' i.1)‖ := abs_norm_sub_norm_le _ _
        _ = dist (z i.1) (z' i.1) := by
          rw [sub_sub_sub_cancel_left, norm_sub_rev, dist_eq_norm]
        _ ≤ dist z z' := dist_le_pi_dist z z' i.1
    have hpt : tupleGenRadius f y z ≤ tupleGenRadius f y z' + L * dist z z' := by
      have habs :
          |tupleGenRadius f y z - tupleGenRadius f y z'| ≤ L * dist z z' :=
        (hLip hpz hpz').trans (mul_le_mul_of_nonneg_left hsupd hL0)
      linarith [(abs_sub_le_iff.mp habs).1]
    have hrad_le : tupleRestrictedRad (Y : Set X) f z ≤ tupleGenRadius f y z :=
      csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact hf.1 _⟩ (mem_image_of_mem _ hyY)
    exact hrad_le.trans hpt
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [one_sided x x' hxM hx'M]
  · rw [dist_comm]
    linarith [one_sided x' x hx'M hxM]

end TupleMetricsAndProposition43

/-! ### Definition 4.4 and Theorem 4.5: metric-$\tau$ upper semicontinuity -/

section UpperSemicontinuity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A subset `W : Set X` is open with respect to `mode : TopologyMode` iff its complement is
`mode`-closed. -/
@[expose] def IsOpenTau (mode : TopologyMode) (W : Set X) : Prop :=
  IsClosedTau mode Wᶜ

@[simp]
theorem isOpenTau_norm_iff {W : Set X} : IsOpenTau .norm W ↔ IsOpen W := by
  rw [IsOpenTau, isClosedTau_norm_iff, isClosed_compl_iff]

@[simp]
theorem isOpenTau_weak_iff {W : Set X} :
    IsOpenTau .weak W ↔ IsOpen (toWeakSpace ℝ X '' W) := by
  rw [IsOpenTau, isClosedTau_weak_iff, Set.image_compl_eq (toWeakSpace ℝ X).bijective,
    isClosed_compl_iff]

/-- **Definition 4.4**: a set-valued map $\Phi : T \to 2^X$ from a topological space $T$ is
**$\tau$-upper semicontinuous** if for every $t_0 \in T$ and every $\tau$-open set $W \subseteq X$
containing $\Phi(t_0)$, there exists a neighborhood $U \in \mathcal{N}(t_0)$ such that
$\Phi(t) \subseteq W$ for all $t \in U$. -/
@[expose] def IsSetValuedUpperSemicontinuous {T : Type*} [TopologicalSpace T]
    (mode : TopologyMode) (Φ : T → Set X) : Prop :=
  ∀ (t₀ : T) (W : Set X), IsOpenTau mode W → Φ t₀ ⊆ W →
    ∃ U ∈ 𝓝 t₀, ∀ t ∈ U, Φ t ⊆ W

/-- **Theorem 4.5**: let $Y$ be a subspace of $X$ such that $(X, Y, \mathcal{F}(X))$ has
$\tau$-$\mathscr{F}_{cwm}$-SACP. Then for every $N > 0$ and every
$f \in \mathscr{F}_{cwm}(\{0, \dots, N-1\})$, the restricted center map
$x \mapsto \mathrm{Cent}_Y^f(x)$ is metric-$\tau$ upper semicontinuous. -/
theorem isSetValuedUpperSemicontinuous_tupleRestrictedCent (Y : Submodule ℝ X)
    {mode : TopologyMode} (hsacp : HasTauFSACP mode (Y : Set X) (NonemptyFiniteSets X) familyCwm)
    {N : ℕ} (hN : 0 < N) {f : BoundedNonnegFn (univ : Set (Fin N)) → ℝ}
    (hf : f ∈ familyCwm (univ : Set (Fin N))) :
    IsSetValuedUpperSemicontinuous mode (tupleRestrictedCent (Y : Set X) f) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  intro x₀ W hW_open hsub
  by_contra! hnot
  have hex (n : ℕ) : ∃ x ∈ Metric.ball x₀ (1 / ((n : ℝ) + 1)),
      ∃ y ∈ tupleRestrictedCent (Y : Set X) f x, y ∉ W := by
    have hball : Metric.ball x₀ (1 / ((n : ℝ) + 1)) ∈ 𝓝 x₀ :=
      Metric.ball_mem_nhds x₀ (by positivity)
    obtain ⟨x, hx, hnsub⟩ := hnot (Metric.ball x₀ (1 / ((n : ℝ) + 1))) hball
    obtain ⟨y, hy, hyW⟩ := not_subset.mp hnsub
    exact ⟨x, hx, y, hy, hyW⟩
  choose xseq hxseq_ball yseq hyseq_cent hyseq_notW using hex
  have hxseq_tend : Tendsto xseq atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun n hn ↦ ?_⟩
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    have h1 : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hpos]
      have hK_lt : 1 / ε < (n : ℝ) + 1 := hK.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
      have hmul := (div_lt_iff₀ hε).mp hK_lt
      linarith
    exact (Metric.mem_ball.mp (hxseq_ball n)).trans h1
  let B : Set (Fin N → X) := insert x₀ (range xseq)
  have hB : IsBounded B :=
    (hxseq_tend.cauchySeq.isBounded_range).insert x₀
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hB
  have hx₀M : ‖x₀‖ ≤ max M 0 := (hM x₀ (mem_insert _ _)).trans (le_max_left M 0)
  have hxseqM (n : ℕ) : ‖xseq n‖ ≤ max M 0 :=
    (hM (xseq n) (mem_insert_of_mem _ (mem_range_self n))).trans (le_max_left M 0)
  let M' : ℝ := max M 0
  have hM'0 : 0 ≤ M' := le_max_right M 0
  have hyseq_norm (n : ℕ) : ‖yseq n‖ ≤ 2 * M' + 1 := by
    have h1 := norm_le_of_mem_tupleRestrictedCent hN Y hf.1 hf.2.2 (xseq n) (hyseq_cent n)
    linarith [hxseqM n]
  let R : ℝ := 3 * M' + 1
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨L₁, hL₁0, hLip₁⟩ :=
    lipschitzOn_bounded_of_mem_familyCm univ_nonempty (familyCwm_subset_familyCm hf) hR0
  obtain ⟨L₂, hL₂0, hLip₂⟩ :=
    lipschitzOn_bounded_tupleRestrictedRad hN Y (familyCwm_subset_familyCm hf) hB
  have hdiff_bound (n : ℕ) :
      tupleGenRadius f (yseq n) x₀ - tupleRestrictedRad (Y : Set X) f x₀ ≤
        (L₁ + L₂) * dist (xseq n) x₀ := by
    have hp0 : (tupleDistProfile (yseq n) x₀).supNorm ≤ R := by
      rw [BoundedNonnegFn.supNorm_le_iff univ_nonempty]
      intro i
      change ‖yseq n - x₀ i.1‖ ≤ R
      calc
        ‖yseq n - x₀ i.1‖ ≤ ‖yseq n‖ + ‖x₀ i.1‖ := norm_sub_le _ _
        _ ≤ (2 * M' + 1) + M' := add_le_add (hyseq_norm n) ((norm_le_pi_norm x₀ i.1).trans hx₀M)
        _ = R := by dsimp [R]; ring
    have hpn : (tupleDistProfile (yseq n) (xseq n)).supNorm ≤ R := by
      rw [BoundedNonnegFn.supNorm_le_iff univ_nonempty]
      intro i
      change ‖yseq n - xseq n i.1‖ ≤ R
      calc
        ‖yseq n - xseq n i.1‖ ≤ ‖yseq n‖ + ‖xseq n i.1‖ := norm_sub_le _ _
        _ ≤ (2 * M' + 1) + M' :=
          add_le_add (hyseq_norm n) ((norm_le_pi_norm (xseq n) i.1).trans (hxseqM n))
        _ = R := by dsimp [R]; ring
    have hsupd : BoundedNonnegFn.supDist (tupleDistProfile (yseq n) x₀)
        (tupleDistProfile (yseq n) (xseq n)) ≤ dist (xseq n) x₀ := by
      rw [BoundedNonnegFn.supDist_le_iff univ_nonempty]
      intro i
      change |‖yseq n - x₀ i.1‖ - ‖yseq n - xseq n i.1‖| ≤ dist (xseq n) x₀
      calc
        |‖yseq n - x₀ i.1‖ - ‖yseq n - xseq n i.1‖| ≤
            ‖(yseq n - x₀ i.1) - (yseq n - xseq n i.1)‖ := abs_norm_sub_norm_le _ _
        _ = dist (xseq n i.1) (x₀ i.1) := by rw [sub_sub_sub_cancel_left, dist_eq_norm]
        _ ≤ dist (xseq n) x₀ := dist_le_pi_dist (xseq n) x₀ i.1
    have hterm1 : tupleGenRadius f (yseq n) x₀ - tupleGenRadius f (yseq n) (xseq n) ≤
        L₁ * dist (xseq n) x₀ := by
      have habs :
          |tupleGenRadius f (yseq n) x₀ - tupleGenRadius f (yseq n) (xseq n)| ≤
            L₁ * dist (xseq n) x₀ :=
        (hLip₁ hp0 hpn).trans (mul_le_mul_of_nonneg_left hsupd hL₁0)
      exact (abs_sub_le_iff.mp habs).1
    have hterm2 : tupleRestrictedRad (Y : Set X) f (xseq n) - tupleRestrictedRad (Y : Set X) f x₀ ≤
        L₂ * dist (xseq n) x₀ :=
      (abs_sub_le_iff.mp (hLip₂ (xseq n) (mem_insert_of_mem _ (mem_range_self n))
        x₀ (mem_insert _ _))).1
    have hy_eq : tupleGenRadius f (yseq n) (xseq n) = tupleRestrictedRad (Y : Set X) f (xseq n) :=
      (hyseq_cent n).2
    linarith
  set F₀ : Set X := range x₀
  have hF₀_fin : F₀ ∈ NonemptyFiniteSets X := ⟨range_nonempty x₀, finite_range x₀⟩
  have hF₀ : IsBounded F₀ := (finite_range x₀).isBounded
  let g : BoundedNonnegFn F₀ → ℝ := inducedRangeFn x₀ f
  have hg_cwm : g ∈ familyCwm F₀ := inducedRangeFn_mem_familyCwm x₀ hf
  have hlim_g : Tendsto (fun n ↦ genRadius g (yseq n) hF₀) atTop
      (𝓝 (restrictedRad (Y : Set X) g hF₀)) := by
    have hup : Tendsto (fun n ↦ restrictedRad (Y : Set X) g hF₀ + (L₁ + L₂) * dist (xseq n) x₀)
        atTop (𝓝 (restrictedRad (Y : Set X) g hF₀)) := by
      have hdist0 : Tendsto (fun n ↦ dist (xseq n) x₀) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hxseq_tend
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hdist0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hup (fun n ↦ ?_) (fun n ↦ ?_)
    · exact restrictedRad_le_genRadius hg_cwm.1 hF₀ (hyseq_cent n).1
    · rw [genRadius_inducedRangeFn, restrictedRad_inducedRangeFn]
      linarith [hdiff_bound n]
  obtain ⟨y₀, hy₀Y, φ, hφ_mono, hφ_lim⟩ :=
    hsacp F₀ hF₀_fin hF₀ g hg_cwm yseq (fun n ↦ (hyseq_cent n).1) hlim_g
  have hφ_rad : Tendsto (fun k ↦ genRadius g (yseq (φ k)) hF₀) atTop
      (𝓝 (restrictedRad (Y : Set X) g hF₀)) :=
    hlim_g.comp hφ_mono.tendsto_atTop
  have hy₀_le : genRadius g y₀ hF₀ ≤ restrictedRad (Y : Set X) g hF₀ :=
    genRadius_le_liminf_of_tendstoTau mode (range_nonempty x₀)
      (familyCwm_subset_familyCm hg_cwm) hF₀ hφ_lim hφ_rad
  have hy₀_cent : y₀ ∈ tupleRestrictedCent (Y : Set X) f x₀ := by
    rw [← restrictedCent_inducedRangeFn]
    exact ⟨hy₀Y, le_antisymm hy₀_le (restrictedRad_le_genRadius hg_cwm.1 hF₀ hy₀Y)⟩
  have hy₀_notW : y₀ ∈ Wᶜ :=
    mem_of_isClosedTau_of_tendstoTau hW_open (fun k ↦ hyseq_notW (φ k)) hφ_lim
  exact hy₀_notW (hsub hy₀_cent)

end UpperSemicontinuity

/-! ### Remark 4.6: three-dimensional counterexample (Deutsch–Kenderov) -/

section Remark46Counterexample

/-- Three-dimensional real vector space equipped with the Deutsch–Kenderov norm
$\|(x_1, x_2, x_3)\| = \sqrt{(\max(|x_2| - 2|x_1|, 0))^2 + x_3^2} + 2|x_1|$,
used in Remark 4.6 to exhibit a one-dimensional subspace $Y$ of a finite-dimensional Banach space
with $\mathscr{F}_{cmc}$-SACP whose restricted Chebyshev center map is not lower
semicontinuous and not continuous. -/
@[ext]
structure DKSpace : Type where
  /-- First coordinate. -/
  x₁ : ℝ
  /-- Second coordinate. -/
  x₂ : ℝ
  /-- Third coordinate. -/
  x₃ : ℝ

namespace DKSpace

/-- The Deutsch–Kenderov norm on `DKSpace`. -/
@[expose] noncomputable def dkNorm (x : DKSpace) : ℝ :=
  Real.sqrt ((max (|x.x₂| - 2 * |x.x₁|) 0) ^ 2 + x.x₃ ^ 2) + 2 * |x.x₁|

instance : Zero DKSpace where zero := ⟨0, 0, 0⟩
instance : Add DKSpace where add x y := ⟨x.x₁ + y.x₁, x.x₂ + y.x₂, x.x₃ + y.x₃⟩
instance : Neg DKSpace where neg x := ⟨-x.x₁, -x.x₂, -x.x₃⟩
instance : Sub DKSpace where sub x y := ⟨x.x₁ - y.x₁, x.x₂ - y.x₂, x.x₃ - y.x₃⟩
instance : SMul ℝ DKSpace where smul r x := ⟨r * x.x₁, r * x.x₂, r * x.x₃⟩

@[simp] theorem zero_x₁ : (0 : DKSpace).x₁ = 0 := rfl
@[simp] theorem zero_x₂ : (0 : DKSpace).x₂ = 0 := rfl
@[simp] theorem zero_x₃ : (0 : DKSpace).x₃ = 0 := rfl
@[simp] theorem add_x₁ (x y : DKSpace) : (x + y).x₁ = x.x₁ + y.x₁ := rfl
@[simp] theorem add_x₂ (x y : DKSpace) : (x + y).x₂ = x.x₂ + y.x₂ := rfl
@[simp] theorem add_x₃ (x y : DKSpace) : (x + y).x₃ = x.x₃ + y.x₃ := rfl
@[simp] theorem neg_x₁ (x : DKSpace) : (-x).x₁ = -x.x₁ := rfl
@[simp] theorem neg_x₂ (x : DKSpace) : (-x).x₂ = -x.x₂ := rfl
@[simp] theorem neg_x₃ (x : DKSpace) : (-x).x₃ = -x.x₃ := rfl
@[simp] theorem sub_x₁ (x y : DKSpace) : (x - y).x₁ = x.x₁ - y.x₁ := rfl
@[simp] theorem sub_x₂ (x y : DKSpace) : (x - y).x₂ = x.x₂ - y.x₂ := rfl
@[simp] theorem sub_x₃ (x y : DKSpace) : (x - y).x₃ = x.x₃ - y.x₃ := rfl
@[simp] theorem smul_x₁ (r : ℝ) (x : DKSpace) : (r • x).x₁ = r * x.x₁ := rfl
@[simp] theorem smul_x₂ (r : ℝ) (x : DKSpace) : (r • x).x₂ = r * x.x₂ := rfl
@[simp] theorem smul_x₃ (r : ℝ) (x : DKSpace) : (r • x).x₃ = r * x.x₃ := rfl

instance : AddCommGroup DKSpace where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance : Module ℝ DKSpace where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [mul_add]
  add_smul r s x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

lemma dkNorm_nonneg (x : DKSpace) : 0 ≤ dkNorm x := by
  dsimp [dkNorm]
  positivity

lemma dkNorm_eq_zero_iff (x : DKSpace) : dkNorm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [dkNorm]⟩
  dsimp [dkNorm] at h
  have hsq_nonneg : 0 ≤ Real.sqrt ((max (|x.x₂| - 2 * |x.x₁|) 0) ^ 2 + x.x₃ ^ 2) :=
    Real.sqrt_nonneg _
  have habs_nonneg : 0 ≤ 2 * |x.x₁| := by positivity
  have h1 : Real.sqrt ((max (|x.x₂| - 2 * |x.x₁|) 0) ^ 2 + x.x₃ ^ 2) = 0 := by linarith
  have h2 : 2 * |x.x₁| = 0 := by linarith
  have hx₁ : x.x₁ = 0 := abs_eq_zero.mp (by linarith)
  rw [Real.sqrt_eq_zero (by positivity)] at h1
  have hm0 : max (|x.x₂| - 2 * |x.x₁|) 0 = 0 := by
    nlinarith [sq_nonneg (max (|x.x₂| - 2 * |x.x₁|) 0), sq_nonneg x.x₃]
  have hx₃ : x.x₃ = 0 := by
    nlinarith [sq_nonneg (max (|x.x₂| - 2 * |x.x₁|) 0), sq_nonneg x.x₃]
  have hx₂ : x.x₂ = 0 := by
    have hle : |x.x₂| - 2 * |x.x₁| ≤ 0 := le_max_left _ _ |>.trans_eq hm0
    rw [hx₁, abs_zero] at hle
    exact abs_nonpos_iff.mp (by linarith)
  ext <;> assumption

lemma dkNorm_smul (r : ℝ) (x : DKSpace) : dkNorm (r • x) = |r| * dkNorm x := by
  simp only [dkNorm, smul_x₁, smul_x₂, smul_x₃, abs_mul]
  have hmax : max (|r| * |x.x₂| - 2 * (|r| * |x.x₁|)) 0 =
      |r| * max (|x.x₂| - 2 * |x.x₁|) 0 := by
    calc
      max (|r| * |x.x₂| - 2 * (|r| * |x.x₁|)) 0 =
          max (|r| * (|x.x₂| - 2 * |x.x₁|)) (|r| * 0) := by ring_nf
      _ = |r| * max (|x.x₂| - 2 * |x.x₁|) 0 :=
          (mul_max_of_nonneg _ _ (abs_nonneg r)).symm
  rw [hmax]
  have hsq : (|r| * max (|x.x₂| - 2 * |x.x₁|) 0) ^ 2 + (r * x.x₃) ^ 2 =
      |r| ^ 2 * ((max (|x.x₂| - 2 * |x.x₁|) 0) ^ 2 + x.x₃ ^ 2) := by
    rw [mul_pow, sq_abs]
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg |r|), Real.sqrt_sq (abs_nonneg r)]
  ring

private lemma sqrt_sq_add_sq_le (a₁ b₁ a₂ b₂ : ℝ) :
    Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) ≤
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hcs : a₁ * a₂ + b₁ * b₂ ≤
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
    have hsq : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by
      nlinarith [sq_nonneg (a₁ * b₂ - b₁ * a₂)]
    calc
      a₁ * a₂ + b₁ * b₂ ≤ Real.sqrt ((a₁ * a₂ + b₁ * b₂) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt ((a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) :=
        Real.sqrt_mul (by positivity) _
  calc
    (a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2 =
        (a₁ ^ 2 + b₁ ^ 2) + (a₂ ^ 2 + b₂ ^ 2) + 2 * (a₁ * a₂ + b₁ * b₂) := by ring
    _ ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ^ 2 + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) ^ 2 +
          2 * (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith
    _ = (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) ^ 2 := by ring

private lemma sqrt_sq_add_sub_le {A B W : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) :
    Real.sqrt (A ^ 2 + W ^ 2) - Real.sqrt (B ^ 2 + W ^ 2) ≤ A - B := by
  have hA : 0 ≤ A := hB.trans hBA
  by_cases hsum : Real.sqrt (A ^ 2 + W ^ 2) + Real.sqrt (B ^ 2 + W ^ 2) = 0
  · have h1 : Real.sqrt (A ^ 2 + W ^ 2) = 0 := by
      linarith [Real.sqrt_nonneg (A ^ 2 + W ^ 2), Real.sqrt_nonneg (B ^ 2 + W ^ 2)]
    have h2 : Real.sqrt (B ^ 2 + W ^ 2) = 0 := by
      linarith [Real.sqrt_nonneg (A ^ 2 + W ^ 2), Real.sqrt_nonneg (B ^ 2 + W ^ 2)]
    linarith
  · have hpos : 0 < Real.sqrt (A ^ 2 + W ^ 2) + Real.sqrt (B ^ 2 + W ^ 2) :=
      lt_of_le_of_ne (by positivity) (Ne.symm hsum)
    rw [← mul_le_mul_iff_right₀ hpos]
    have hdiff : (Real.sqrt (A ^ 2 + W ^ 2) + Real.sqrt (B ^ 2 + W ^ 2)) *
        (Real.sqrt (A ^ 2 + W ^ 2) - Real.sqrt (B ^ 2 + W ^ 2)) = A ^ 2 - B ^ 2 := by
      calc
        (Real.sqrt (A ^ 2 + W ^ 2) + Real.sqrt (B ^ 2 + W ^ 2)) *
            (Real.sqrt (A ^ 2 + W ^ 2) - Real.sqrt (B ^ 2 + W ^ 2)) =
            Real.sqrt (A ^ 2 + W ^ 2) ^ 2 - Real.sqrt (B ^ 2 + W ^ 2) ^ 2 := by ring
        _ = (A ^ 2 + W ^ 2) - (B ^ 2 + W ^ 2) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        _ = A ^ 2 - B ^ 2 := by ring
    rw [hdiff]
    have hA_le : A ≤ Real.sqrt (A ^ 2 + W ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg W])
    have hB_le : B ≤ Real.sqrt (B ^ 2 + W ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg W])
    have hAB : 0 ≤ A - B := sub_nonneg.mpr hBA
    calc
      A ^ 2 - B ^ 2 = (A + B) * (A - B) := by ring
      _ ≤ (Real.sqrt (A ^ 2 + W ^ 2) + Real.sqrt (B ^ 2 + W ^ 2)) * (A - B) :=
        mul_le_mul_of_nonneg_right (by linarith) hAB

lemma dkNorm_triangle (x y : DKSpace) : dkNorm (x + y) ≤ dkNorm x + dkNorm y := by
  dsimp [dkNorm]
  set u₁ := 2 * |x.x₁|
  set u₂ := 2 * |y.x₁|
  set u := 2 * |x.x₁ + y.x₁|
  have hu_le : u ≤ u₁ + u₂ := by
    dsimp [u, u₁, u₂]
    linarith [abs_add_le x.x₁ y.x₁]
  set A := max (|x.x₂| - u₁) 0
  set B := max (|y.x₂| - u₂) 0
  set C := max (|x.x₂ + y.x₂| - (u₁ + u₂)) 0
  have hC_le : C ≤ A + B := by
    dsimp [C, A, B]
    refine max_le ?_ (by positivity)
    have h1 : |x.x₂| - u₁ ≤ max (|x.x₂| - u₁) 0 := le_max_left _ _
    have h2 : |y.x₂| - u₂ ≤ max (|y.x₂| - u₂) 0 := le_max_left _ _
    linarith [abs_add_le x.x₂ y.x₂]
  have h1 : Real.sqrt ((max (|x.x₂ + y.x₂| - u) 0) ^ 2 + (x.x₃ + y.x₃) ^ 2) + u ≤
      Real.sqrt (C ^ 2 + (x.x₃ + y.x₃) ^ 2) + (u₁ + u₂) := by
    have hdiff : max (|x.x₂ + y.x₂| - u) 0 - C ≤ (u₁ + u₂) - u := by
      dsimp [C]
      refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
      · linarith [le_max_left (|x.x₂ + y.x₂| - (u₁ + u₂)) 0]
      · linarith [le_max_right (|x.x₂ + y.x₂| - (u₁ + u₂)) 0]
    have hCA : C ≤ max (|x.x₂ + y.x₂| - u) 0 := by
      dsimp [C]
      exact max_le ((sub_le_sub_left hu_le _).trans (le_max_left _ _)) (le_max_right _ _)
    have hsq := sqrt_sq_add_sub_le (W := x.x₃ + y.x₃) (le_max_right _ _) hCA
    linarith
  have h2 : Real.sqrt (C ^ 2 + (x.x₃ + y.x₃) ^ 2) ≤
      Real.sqrt ((A + B) ^ 2 + (x.x₃ + y.x₃) ^ 2) :=
    Real.sqrt_le_sqrt (by gcongr)
  have h3 : Real.sqrt ((A + B) ^ 2 + (x.x₃ + y.x₃) ^ 2) ≤
      Real.sqrt (A ^ 2 + x.x₃ ^ 2) + Real.sqrt (B ^ 2 + y.x₃ ^ 2) :=
    sqrt_sq_add_sq_le A x.x₃ B y.x₃
  linarith

noncomputable instance : Norm DKSpace where
  norm := dkNorm

noncomputable instance : Dist DKSpace where
  dist x y := dkNorm (x - y)

noncomputable instance : NormedAddCommGroup DKSpace :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := dkNorm_nonneg
      norm_eq_zero_iff := dkNorm_eq_zero_iff
      norm_smul := dkNorm_smul
      norm_triangle := dkNorm_triangle }

noncomputable instance : NormedSpace ℝ DKSpace :=
  NormedSpace.ofCore
    { norm_nonneg := dkNorm_nonneg
      norm_eq_zero_iff := dkNorm_eq_zero_iff
      norm_smul := dkNorm_smul
      norm_triangle := dkNorm_triangle }

theorem norm_def (x : DKSpace) : ‖x‖ = dkNorm x := rfl

/-- Linear isomorphism `DKSpace ≃ₗ[ℝ] (Fin 3 → ℝ)` witnessing `dim DKSpace = 3`. -/
@[expose] def toFin3 : DKSpace ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x.x₁, x.x₂, x.x₃]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv x := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl

instance : FiniteDimensional ℝ DKSpace :=
  toFin3.symm.finiteDimensional

theorem finrank_eq_three : Module.finrank ℝ DKSpace = 3 := by
  rw [toFin3.finrank_eq, Module.finrank_fin_fun]

end DKSpace

/-- The one-dimensional subspace $Y = \mathbb{R} \cdot (1, 0, 0)$ of `DKSpace`. -/
@[expose] def dkLineSubmodule : Submodule ℝ DKSpace :=
  Submodule.span ℝ {⟨1, 0, 0⟩}

theorem mem_dkLineSubmodule_iff {y : DKSpace} :
    y ∈ dkLineSubmodule ↔ y.x₂ = 0 ∧ y.x₃ = 0 := by
  rw [dkLineSubmodule, Submodule.mem_span_singleton]
  refine ⟨?_, fun ⟨h2, h3⟩ ↦ ⟨y.x₁, by ext <;> simp [h2, h3]⟩⟩
  rintro ⟨r, rfl⟩
  simp

theorem finrank_dkLineSubmodule : Module.finrank ℝ dkLineSubmodule = 1 := by
  rw [dkLineSubmodule]
  exact finrank_span_singleton (by intro h; have := congr_arg DKSpace.x₁ h; simp at this)

/-- Every finite-dimensional subspace `Y` of a real normed space `E` satisfies
`HasTauFSACP .norm (Y : Set E) (NonemptyFiniteSets E) familyCmc` (Remark 4.6). -/
theorem hasTauFSACP_norm_of_finiteDimensional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Submodule ℝ E) [FiniteDimensional ℝ Y] :
    HasTauFSACP .norm (Y : Set E) (NonemptyFiniteSets E) familyCmc := by
  intro F ⟨hne, hfin⟩ hF f hf v hvY hlim
  have hb : IsBounded (range fun n ↦ genRadius f (v n) hF) :=
    hlim.cauchySeq.isBounded_range
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
  obtain ⟨R, hR⟩ := hf.2.2.2 (max M 0 + 1)
  obtain ⟨t₀, ht₀⟩ := hne
  have hv_bdd (n : ℕ) : ‖v n‖ ≤ max R 0 + ‖t₀‖ := by
    have hsup : (distProfile (v n) hF).supNorm ≤ max R 0 := by
      by_contra! hgt
      have hge := hR (distProfile (v n) hF) ((le_max_left R 0).trans hgt.le)
      have hle : genRadius f (v n) hF ≤ max M 0 := by
        have h1 : ‖f (distProfile (v n) hF)‖ ≤ M :=
          hM (genRadius f (v n) hF) (mem_range_self n)
        rw [Real.norm_of_nonneg (hf.1 _)] at h1
        exact h1.trans (le_max_left M 0)
      change max M 0 + 1 ≤ genRadius f (v n) hF at hge
      linarith
    have hdist : ‖v n - t₀‖ ≤ max R 0 :=
      (distProfile (v n) hF).apply_le_supNorm ⟨t₀, ht₀⟩ |>.trans hsup
    calc
      ‖v n‖ = ‖(v n - t₀) + t₀‖ := by abel_nf
      _ ≤ ‖v n - t₀‖ + ‖t₀‖ := norm_add_le _ _
      _ ≤ max R 0 + ‖t₀‖ := add_le_add_left hdist ‖t₀‖
  let u : ℕ → Y := fun n ↦ ⟨v n, hvY n⟩
  have hu_ball : ∀ n, u n ∈ Metric.closedBall (0 : Y) (max R 0 + ‖t₀‖) := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hv_bdd n
  obtain ⟨y₀, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : Y) (max R 0 + ‖t₀‖)).tendsto_subseq hu_ball
  refine ⟨(y₀ : E), y₀.2, φ, hφ_mono, ?_⟩
  rw [tendstoTau_norm_iff]
  exact (Y.subtypeL.continuous.tendsto y₀).comp hφ_lim

/-- **Remark 4.6 (failure of lower semicontinuity)**: for `X = DKSpace` and the 1-dimensional
subspace `Y = dkLineSubmodule`, `(X, Y, NonemptyFiniteSets X)` has
`HasTauFSACP .norm (Y : Set X) (NonemptyFiniteSets X) familyCmc`, yet the restricted Chebyshev
center map $x \mapsto \mathrm{Cent}_Y(\{x\})$ is not lower semicontinuous at $x_0 = (0, 1, 0)$. -/
theorem not_lowerSemicontinuous_dkRestrictedChebyshevCent :
    ∃ (x₀ : DKSpace) (W : Set DKSpace), IsOpen W ∧
      (restrictedChebyshevCent (dkLineSubmodule : Set DKSpace)
        (isBounded_singleton (x := x₀)) ∩ W).Nonempty ∧
      ¬ ∃ U ∈ 𝓝 x₀, ∀ x ∈ U,
        (restrictedChebyshevCent (dkLineSubmodule : Set DKSpace)
          (isBounded_singleton (x := x)) ∩ W).Nonempty := by
  let x₀ : DKSpace := ⟨0, 1, 0⟩
  let s₀ : ({x₀} : Set DKSpace) := ⟨x₀, mem_singleton x₀⟩
  let W : Set DKSpace := {z : DKSpace | 1 / 4 < z.x₁}
  have hW_open : IsOpen W := by
    have hx1 : Continuous (fun z : DKSpace ↦ z.x₁) :=
      (continuous_apply (0 : Fin 3)).comp DKSpace.toFin3.toContinuousLinearEquiv.continuous
    exact isOpen_lt continuous_const hx1
  have hy_star : (⟨1 / 2, 0, 0⟩ : DKSpace) ∈
      restrictedChebyshevCent (dkLineSubmodule : Set DKSpace)
        (isBounded_singleton (x := x₀)) ∩ W := by
    refine ⟨⟨mem_dkLineSubmodule_iff.mpr ⟨rfl, rfl⟩, ?_⟩, ?_⟩
    · have h0 : chebyshevRadius (⟨1 / 2, 0, 0⟩ : DKSpace) (isBounded_singleton (x := x₀)) = 1 := by
        have hdist : ‖(⟨1 / 2, 0, 0⟩ : DKSpace) - x₀‖ = 1 := by
          rw [DKSpace.norm_def]
          norm_num [DKSpace.dkNorm, x₀]
        rw [chebyshevRadius_eq_sSup]
        refine le_antisymm
          (csSup_le ⟨‖(⟨1 / 2, 0, 0⟩ : DKSpace) - x₀‖, mem_range_self s₀⟩ ?_) ?_
        · rintro _ ⟨⟨s, hs⟩, rfl⟩
          obtain rfl := mem_singleton_iff.mp hs
          exact hdist.le
        · have hle : ‖(⟨1 / 2, 0, 0⟩ : DKSpace) - x₀‖ ≤
              sSup (range fun t : ({x₀} : Set DKSpace) ↦
                ‖(⟨1 / 2, 0, 0⟩ : DKSpace) - (t : DKSpace)‖) :=
            le_csSup ⟨1, by
              rintro _ ⟨⟨s, hs⟩, rfl⟩
              obtain rfl := mem_singleton_iff.mp hs
              exact hdist.le⟩ (mem_range_self s₀)
          linarith [hdist, hle]
      have hrad_le_one :
          restrictedChebyshevRad (dkLineSubmodule : Set DKSpace)
            (isBounded_singleton (x := x₀)) ≤ 1 := by
        rw [restrictedChebyshevRad_eq_sInf, ← h0]
        refine csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ (mem_dkLineSubmodule_iff.mpr ⟨rfl, rfl⟩))
        rintro _ ⟨y, _, rfl⟩
        dsimp only
        rw [chebyshevRadius_eq_sSup]
        exact (norm_nonneg _).trans (le_csSup ⟨‖y - x₀‖, by
          rintro _ ⟨⟨s, hs⟩, rfl⟩
          obtain rfl := mem_singleton_iff.mp hs
          exact le_rfl⟩ (mem_range_self s₀))
      have hrad_ge_one :
          1 ≤ restrictedChebyshevRad (dkLineSubmodule : Set DKSpace)
            (isBounded_singleton (x := x₀)) := by
        rw [restrictedChebyshevRad_eq_sInf]
        have hY_ne : (dkLineSubmodule : Set DKSpace).Nonempty := ⟨0, dkLineSubmodule.zero_mem⟩
        refine le_csInf (hY_ne.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        have h1 : 1 ≤ ‖y - x₀‖ := by
          rw [DKSpace.norm_def]
          dsimp [DKSpace.dkNorm, x₀]
          obtain ⟨hy2, hy3⟩ := mem_dkLineSubmodule_iff.mp hy
          simp only [hy2, hy3, zero_sub, abs_neg, abs_one]
          have h0sq : ((-0 : ℝ) ^ 2) = 0 := by norm_num
          rw [h0sq, add_zero, Real.sqrt_sq (le_max_right _ _)]
          linarith [le_max_left (1 - 2 * |y.x₁ - 0|) 0]
        dsimp only
        rw [chebyshevRadius_eq_sSup]
        have hle : ‖y - x₀‖ ≤ sSup (range fun t : ({x₀} : Set DKSpace) ↦ ‖y - (t : DKSpace)‖) :=
          le_csSup ⟨‖y - x₀‖, by
            rintro _ ⟨⟨s, hs⟩, rfl⟩
            obtain rfl := mem_singleton_iff.mp hs
            exact le_rfl⟩ (mem_range_self s₀)
        exact h1.trans hle
      have hrad_eq_one :
          restrictedChebyshevRad (dkLineSubmodule : Set DKSpace)
            (isBounded_singleton (x := x₀)) = 1 :=
        le_antisymm hrad_le_one hrad_ge_one
      exact h0.trans hrad_eq_one.symm
    · dsimp [W]
      norm_num
  refine ⟨x₀, W, hW_open, ⟨⟨1 / 2, 0, 0⟩, hy_star⟩, ?_⟩
  rintro ⟨U, hU, hU_meet⟩
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  let xδ : DKSpace := ⟨0, 1, δ⟩
  let sδ : ({xδ} : Set DKSpace) := ⟨xδ, mem_singleton xδ⟩
  have hxδ_mem : xδ ∈ U := by
    apply hrU
    rw [Metric.mem_ball, dist_eq_norm, DKSpace.norm_def]
    have hnorm : DKSpace.dkNorm (xδ - x₀) = δ := by
      dsimp [DKSpace.dkNorm, xδ, x₀]
      simp [Real.sqrt_sq hδ_pos.le]
    rw [hnorm]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨y, hy_cent, hyW⟩ := hU_meet xδ hxδ_mem
  obtain ⟨hyY, hy_eq⟩ := hy_cent
  obtain ⟨hy2, hy3⟩ := mem_dkLineSubmodule_iff.mp hyY
  let y_ref : DKSpace := ⟨0, 0, 0⟩
  have hy_ref_mem : y_ref ∈ dkLineSubmodule := dkLineSubmodule.zero_mem
  have h_ref_dist : ‖y_ref - xδ‖ = Real.sqrt (1 + δ ^ 2) := by
    rw [DKSpace.norm_def]
    dsimp [DKSpace.dkNorm, y_ref, xδ]
    norm_num
  have h_ref_rad : chebyshevRadius y_ref (isBounded_singleton (x := xδ)) =
      Real.sqrt (1 + δ ^ 2) := by
    rw [chebyshevRadius_eq_sSup]
    refine le_antisymm (csSup_le ⟨‖y_ref - xδ‖, mem_range_self sδ⟩ ?_) ?_
    · rintro _ ⟨⟨s, hs⟩, rfl⟩
      obtain rfl := mem_singleton_iff.mp hs
      exact h_ref_dist.le
    · exact h_ref_dist ▸ le_csSup ⟨Real.sqrt (1 + δ ^ 2), by
        rintro _ ⟨⟨s, hs⟩, rfl⟩
        obtain rfl := mem_singleton_iff.mp hs
        exact h_ref_dist.le⟩ (mem_range_self sδ)
  have hy_rad_le : chebyshevRadius y (isBounded_singleton (x := xδ)) ≤
      Real.sqrt (1 + δ ^ 2) := by
    have hy_cheb : chebyshevRadius y (isBounded_singleton (x := xδ)) =
        restrictedChebyshevRad (dkLineSubmodule : Set DKSpace) (isBounded_singleton (x := xδ)) :=
      hy_eq
    rw [hy_cheb, restrictedChebyshevRad_eq_sInf, ← h_ref_rad]
    refine csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ hy_ref_mem)
    rintro _ ⟨z, _, rfl⟩
    dsimp only
    rw [chebyshevRadius_eq_sSup]
    exact (norm_nonneg _).trans (le_csSup ⟨‖z - xδ‖, by
      rintro _ ⟨⟨s, hs⟩, rfl⟩
      obtain rfl := mem_singleton_iff.mp hs
      exact le_rfl⟩ (mem_range_self sδ))
  have hy_dist_le : ‖y - xδ‖ ≤ Real.sqrt (1 + δ ^ 2) := by
    have h1 : ‖y - xδ‖ ≤ chebyshevRadius y (isBounded_singleton (x := xδ)) := by
      rw [chebyshevRadius_eq_sSup]
      exact le_csSup ⟨‖y - xδ‖, by
        rintro _ ⟨⟨s, hs⟩, rfl⟩
        obtain rfl := mem_singleton_iff.mp hs
        exact le_rfl⟩ (mem_range_self sδ)
    exact h1.trans hy_rad_le
  have hy1_pos : (1 / 4 : ℝ) < y.x₁ := hyW
  have hy1_nonneg : 0 ≤ y.x₁ := by linarith
  have hnorm_y : ‖y - xδ‖ =
      Real.sqrt ((max (1 - 2 * y.x₁) 0) ^ 2 + δ ^ 2) + 2 * y.x₁ := by
    rw [DKSpace.norm_def]
    dsimp [DKSpace.dkNorm, xδ]
    simp only [hy2, hy3, zero_sub, sub_zero, abs_neg, abs_one, abs_of_nonneg hy1_nonneg,
      even_two, Even.neg_pow]
  have hsqrt_le : Real.sqrt ((max (1 - 2 * y.x₁) 0) ^ 2 + δ ^ 2) ≤
      Real.sqrt (1 + δ ^ 2) - 2 * y.x₁ := by
    linarith [hnorm_y ▸ hy_dist_le]
  have hrhs_nonneg : 0 ≤ Real.sqrt (1 + δ ^ 2) - 2 * y.x₁ :=
    (Real.sqrt_nonneg _).trans hsqrt_le
  have hsq_le : (max (1 - 2 * y.x₁) 0) ^ 2 + δ ^ 2 ≤ (Real.sqrt (1 + δ ^ 2) - 2 * y.x₁) ^ 2 := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ (max (1 - 2 * y.x₁) 0) ^ 2 + δ ^ 2)
    nlinarith [Real.sqrt_nonneg ((max (1 - 2 * y.x₁) 0) ^ 2 + δ ^ 2)]
  have hsq_expand : (Real.sqrt (1 + δ ^ 2) - 2 * y.x₁) ^ 2 =
      1 + δ ^ 2 - 4 * y.x₁ * Real.sqrt (1 + δ ^ 2) + 4 * y.x₁ ^ 2 := by
    calc
      (Real.sqrt (1 + δ ^ 2) - 2 * y.x₁) ^ 2 =
          Real.sqrt (1 + δ ^ 2) ^ 2 - 4 * y.x₁ * Real.sqrt (1 + δ ^ 2) + 4 * y.x₁ ^ 2 := by ring
      _ = 1 + δ ^ 2 - 4 * y.x₁ * Real.sqrt (1 + δ ^ 2) + 4 * y.x₁ ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
  have hsqrt_gt_one : 1 < Real.sqrt (1 + δ ^ 2) := by
    rw [Real.lt_sqrt zero_le_one]
    nlinarith
  have hmax_ge : 1 - 2 * y.x₁ ≤ max (1 - 2 * y.x₁) 0 := le_max_left _ _
  have hmax_nonneg : 0 ≤ max (1 - 2 * y.x₁) 0 := le_max_right _ _
  have hsq_max : (1 - 2 * y.x₁) ^ 2 ≤ (max (1 - 2 * y.x₁) 0) ^ 2 := by
    by_cases h12 : 1 - 2 * y.x₁ ≤ 0
    · have hm0 : max (1 - 2 * y.x₁) 0 = 0 := max_eq_right h12
      rw [hm0]
      nlinarith
    · push Not at h12
      rw [max_eq_left h12.le]
  nlinarith

/-- **Remark 4.6 (failure of set-valued continuity)**: for `X = DKSpace` and the 1-dimensional
subspace `Y = dkLineSubmodule`, `(X, Y, NonemptyFiniteSets X)` has
`HasTauFSACP .norm (Y : Set X) (NonemptyFiniteSets X) familyCmc`, yet the restricted Chebyshev
center map $x \mapsto \mathrm{Cent}_Y(\{x\})$ is not continuous at $x_0 = (0, 1, 0)$. -/
theorem not_continuous_dkRestrictedChebyshevCent :
    ¬ ∀ (x₀ : DKSpace) (W : Set DKSpace), IsOpen W →
      (restrictedChebyshevCent (dkLineSubmodule : Set DKSpace)
        (isBounded_singleton (x := x₀)) ∩ W).Nonempty →
      ∃ U ∈ 𝓝 x₀, ∀ x ∈ U,
        (restrictedChebyshevCent (dkLineSubmodule : Set DKSpace)
          (isBounded_singleton (x := x)) ∩ W).Nonempty := by
  intro hcont
  obtain ⟨x₀, W, hW, hne, hnot⟩ := not_lowerSemicontinuous_dkRestrictedChebyshevCent
  exact hnot (hcont x₀ W hW hne)

end Remark46Counterexample

end Papers.arxiv_2501_03347
